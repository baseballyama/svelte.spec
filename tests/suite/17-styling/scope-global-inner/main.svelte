<script>
	let { cls } = $props();
</script>

<div class="root">{@html '<p class="bar"><em>e</em></p>'}</div>
<section class={cls}>{@html '<p class="q">q</p>'}</section>
{@html '<p class="outside">o</p>'}

<style>
	div > :global(p) { color: red; }
	div > :global(p) > :global(em) { font-weight: bold; }
	.root :global(.bar) { background-color: red; }
	.root2 :global(p) { color: blue; }
</style>
