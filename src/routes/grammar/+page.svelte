<script>
	import ChapterView from '../../lib/components/ChapterView.svelte';

	let { data } = $props();

	const chapter = $derived(data.chapter ? data.toc.find((c) => c.slug === data.chapter?.slug) : undefined);
</script>

<svelte:head>
	<title>Grammar · Svelte 5 Language Specification</title>
</svelte:head>

{#if chapter && data.chapter}
	<ChapterView {chapter} components={data.components} toc={data.toc} prev={data.chapter.prev} next={data.chapter.next} />
{:else}
	<main class="page narrow">
		<h1>Grammar</h1>
		<p>Annex A (the collected grammar) has not been written yet. Grammar productions appear in the clauses that define each construct.</p>
	</main>
{/if}
