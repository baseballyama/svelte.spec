<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="c"><section>t</section><Child><section class="c">t</section><b class="c" slot="x">t</b><i>t</i></Child>{#if on}{#if on}t{/if}{#each [1] as _}tt{:else}t{/each}{/if}</section><div class="c"><div><Child>t<p slot="x">t</p>t</Child></div><span class="c">t</span></div>{#each [1,2] as _}<section class="c">t</section>{:else}{#each [1,2] as _}t{/each}{/each}<p class="a">t</p><i class="probe"></i>

<style>
	.c ~ :root {
		border-top-style: dotted;
	}
	.a ~ :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
