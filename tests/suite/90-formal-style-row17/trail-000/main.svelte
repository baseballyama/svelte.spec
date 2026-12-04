<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="c">t</p><Child><p slot="x">t</p><section>t</section></Child>{#if off}{#each [1,2] as _}{#if on}t<span>t</span>{/if}{/each}{/if}<i class="probe"></i>

<style>
	.a + :root {
		border-top-style: dotted;
	}
	p + :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
