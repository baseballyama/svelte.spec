<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="a"><section><Child>t<i class="c" slot="x">t</i></Child></section></div><Child>t{#if on}<span class="c">t</span><p>t</p>{/if}<p slot="x">t</p></Child>{#if off}{#if off}<i>t</i>{:else}{#each [1,2] as _}<p>t</p>{:else}<i class="c">t</i>{/each}{#each [] as _}<span class="c">t</span>{/each}{/if}t{/if}<Child>{#each [1] as _}{#if off}t{/if}{:else}<span>t</span>{/each}<i class="a" slot="x">t</i>{#each [1,2] as _}{#if on}t{:else}<span class="a">t</span>{/if}{/each}</Child><i class="probe"></i>

<style>
	.a > section :root {
		border-top-style: dotted;
	}
	.c + :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
