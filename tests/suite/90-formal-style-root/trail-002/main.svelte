<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">t</p>{#if on}<p>t</p>{/if}{#each [1] as _}<div><p class="a">t</p><section>ttt</section><Child><p class="c" slot="x">t</p>t</Child></div>{#each [1,2] as _}<i class="c">t</i>{:else}{#if on}t{/if}{/each}{/each}<Child>{#each [1] as _}<p class="c">t</p>{#if on}<span>t</span>{:else}<i>t</i>{/if}{/each}<span class="a">t</span><p class="c">t</p><b slot="x">t</b></Child><i class="probe"></i>

<style>
	p + :root {
		border-top-style: dotted;
	}
	div :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
