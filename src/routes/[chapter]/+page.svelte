<script>
	import ChapterView from '../../lib/components/ChapterView.svelte';
	import { chapter_label } from '../../lib/toc.js';

	let { data } = $props();

	const chapter = $derived(data.toc.find((c) => c.slug === data.chapter.slug));
</script>

<svelte:head>
	{#if chapter}
		<title>{chapter_label(chapter)} {chapter.title.replace(/`/g, '')} · Svelte 5 Language Specification</title>
	{/if}
</svelte:head>

{#if chapter}
	{#key chapter.slug}
		<ChapterView {chapter} components={data.components} toc={data.toc} prev={data.chapter.prev} next={data.chapter.next} />
	{/key}
{/if}
