<script>
	import { resolve } from '$app/paths';
	import Title from '../lib/components/Title.svelte';
	import TocTree from '../lib/components/TocTree.svelte';
	import { chapter_label, chapter_tree } from '../lib/toc.js';

	let { data } = $props();

	const chapters = $derived(data.toc.filter((c) => !c.annex));
	const annexes = $derived(data.toc.filter((c) => c.annex));
</script>

<svelte:head>
	<title>Svelte 5 Language Specification</title>
	<meta
		name="description"
		content="Unofficial draft specification of the Svelte 5 language: syntax, static semantics and runtime semantics, with a conformance test suite."
	/>
</svelte:head>

<main class="page front">
	<div class="title-block">
		<p class="status"><span class="status-badge">Draft</span> Unofficial</p>
		<h1 class="doc-title">Svelte 5 Language Specification</h1>
		<dl class="doc-meta">
			<dt>Reference implementation</dt>
			<dd><a href="https://www.npmjs.com/package/svelte/v/{data.version}"><code>svelte@{data.version}</code></a></dd>
			<dt>Conformance suite</dt>
			<dd><a href="{data.repo}/tree/main/tests/suite">tests/suite</a> (<a href={resolve('/coverage')}>requirement coverage</a>)</dd>
			<dt>Grammar</dt>
			<dd><a href={resolve('/grammar')}>Annex A</a></dd>
			<dt>Source</dt>
			<dd><a href={data.repo}>{data.repo.replace('https://', '')}</a></dd>
		</dl>
		<p class="abstract">
			<strong>This is an unofficial, community-written draft. It is not published or endorsed by the Svelte team.</strong> Where it
			disagrees with Svelte, the <a href="https://svelte.dev/docs">Svelte documentation</a> and the released <code>svelte</code> package are
			authoritative.
		</p>
		<p class="abstract">
			This document specifies the Svelte 5 component language: the syntax of component source text, the static semantics a compiler
			enforces, and the observable runtime behavior of compiled components on the client and the server. It is accompanied by a conformance
			test suite that an independent compiler and runtime can run to check that they implement this specification.
		</p>
	</div>

	<section class="front-toc" aria-labelledby="contents-heading">
		<h2 id="contents-heading">Contents</h2>
		{#if data.toc.length === 0}
			<p>No chapters yet.</p>
		{/if}
		{#each [chapters, annexes] as group, g (g)}
			{#if group.length > 0}
				<ol class="toc-chapters">
					{#each group as chapter (chapter.slug)}
						<li>
							<details open={!chapter.annex}>
								<summary>
									<a href={resolve('/[chapter]', { chapter: chapter.slug })}>
										<span class="toc-num">{chapter_label(chapter)}</span>
										<span class="toc-title"><Title text={chapter.title} /></span>
									</a>
									{#if chapter.placeholder}<span class="tag">placeholder</span>{/if}
								</summary>
								<TocTree
									nodes={chapter_tree(chapter)}
									href={(id) => `${resolve('/[chapter]', { chapter: chapter.slug })}#${id}`}
									depth={1}
								/>
							</details>
						</li>
					{/each}
				</ol>
			{/if}
		{/each}
	</section>
</main>
