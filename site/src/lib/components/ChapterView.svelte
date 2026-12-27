<script>
	import { resolve } from '$app/paths';
	import Title from './Title.svelte';
	import TocTree from './TocTree.svelte';
	import { chapter_label, chapter_tree } from '../toc.js';

	/**
	 * @type {{
	 *   chapter: import('../toc.js').TocChapter,
	 *   components: import('svelte').Component[],
	 *   toc: import('../toc.js').TocChapter[],
	 *   prev?: { slug: string, number: string, title: string, annex: boolean } | null,
	 *   next?: { slug: string, number: string, title: string, annex: boolean } | null
	 * }}
	 */
	let { chapter, components, toc, prev = null, next = null } = $props();

	const tree = $derived(chapter_tree(chapter));

	let active = $state('');
	let drawer = $state(false);
	/** @type {HTMLElement | undefined} */
	let article = $state();

	$effect(() => {
		if (!article) return;
		const targets = /** @type {HTMLElement[]} */ ([...article.querySelectorAll('section.clause[id], .sec-heading[id]')]);
		let frame = 0;
		const update = () => {
			frame = 0;
			let current = targets[0]?.id ?? '';
			for (const el of targets) {
				if (el.getBoundingClientRect().top <= 96) current = el.id;
				else break;
			}
			// at the end of the page, sections too short to reach the top count once visible
			if (window.innerHeight + window.scrollY >= document.documentElement.scrollHeight - 2) {
				for (const el of targets) {
					if (el.getBoundingClientRect().top < window.innerHeight * 0.6) current = el.id;
				}
			}
			active = current;
		};
		const schedule = () => {
			if (!frame) frame = requestAnimationFrame(update);
		};
		update();
		window.addEventListener('scroll', schedule, { passive: true });
		window.addEventListener('resize', schedule);
		return () => {
			window.removeEventListener('scroll', schedule);
			window.removeEventListener('resize', schedule);
			if (frame) cancelAnimationFrame(frame);
		};
	});

	/** @param {string} id */
	const href = (id) => `#${id}`;
</script>

<div class={['chapter-layout', { 'drawer-open': drawer }]}>
	<button class="toc-fab" onclick={() => (drawer = !drawer)} aria-expanded={drawer} aria-controls="sidebar">
		{drawer ? 'Close' : 'Contents'}
	</button>

	<aside class="sidebar" id="sidebar" aria-label="Table of contents">
		<nav>
			<ol class="sidebar-chapters">
				{#each toc as c (c.slug)}
					<li class={{ current: c.slug === chapter.slug }}>
						<a href={resolve('/[chapter]', { chapter: c.slug })} aria-current={c.slug === chapter.slug ? 'page' : undefined}>
							<span class="toc-num">{chapter_label(c)}</span>
							<span class="toc-title"><Title text={c.title} /></span>
						</a>
						{#if c.slug === chapter.slug && tree.length > 0}
							<TocTree nodes={tree} {href} {active} collapsible onnavigate={() => (drawer = false)} />
						{/if}
					</li>
				{/each}
			</ol>
		</nav>
	</aside>

	<main class="chapter" bind:this={article}>
		<section class="clause chapter-clause" id={chapter.id}>
			<h1 class="chapter-title">
				<a class="secnum" href="#{chapter.id}">{chapter_label(chapter)}</a>
				<Title text={chapter.title} />
			</h1>
			{#if chapter.placeholder}
				<p class="placeholder-banner">This chapter contains placeholder content.</p>
			{/if}
		</section>

		{#each chapter.clauses as clause, i (clause.key)}
			{const Content = $derived(components[i])}
			{#if clause.index}
				<div class="clause-body index-body">
					<Content />
				</div>
			{:else}
				<section class="clause" id={clause.id}>
					<h2 class="clause-title">
						<a class="secnum" href="#{clause.id}">{clause.number}</a>
						<Title text={clause.title} />
					</h2>
					{#if clause.placeholder && !chapter.placeholder}
						<p class="placeholder-banner">This clause contains placeholder content.</p>
					{/if}
					<div class="clause-body">
						<Content />
					</div>
				</section>
			{/if}
		{/each}

		<nav class="pager" aria-label="Chapters">
			{#if prev}
				<a class="prev" href={resolve('/[chapter]', { chapter: prev.slug })}>
					<span class="pager-dir">Previous</span>
					<span><span class="toc-num">{chapter_label(prev)}</span> <Title text={prev.title} /></span>
				</a>
			{:else}
				<span></span>
			{/if}
			{#if next}
				<a class="next" href={resolve('/[chapter]', { chapter: next.slug })}>
					<span class="pager-dir">Next</span>
					<span><span class="toc-num">{chapter_label(next)}</span> <Title text={next.title} /></span>
				</a>
			{/if}
		</nav>
	</main>
</div>
