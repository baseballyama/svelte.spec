<script>
	let tag = $state('div');
</script>

<button onclick={() => (tag = 'section')}>section</button>
<div><p class="a">x</p></div>
<svelte:element this={tag}><p class="b">y</p></svelte:element>
<article><p class="c">z</p></article>

<style>
	:is(div, section) p { color: red; }
	:where(div, section) p { font-weight: bold; }
</style>
