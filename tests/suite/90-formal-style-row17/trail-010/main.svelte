<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div><p class="a">t</p><p>t</p><Child><section class="c">t</section><span>t</span><p class="c" slot="x">t</p></Child></div>{#if off}{#each [1,2] as _}{#if on}<span>t</span>{/if}{#if on}<p class="a">t</p>{:else}<i class="a">t</i><div class="a">t</div>{/if}{/each}<div>tt</div>{/if}<Child>t<i slot="x">t</i>t<p>t</p></Child><i class="probe"></i>

<style>
	p + :root {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
