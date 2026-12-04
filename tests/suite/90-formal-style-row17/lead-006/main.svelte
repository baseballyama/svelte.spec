<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="a"><Child><i slot="x">t</i>{#if off}t{/if}</Child>{#if off}{#each [1,2] as _}tt{/each}{:else}<p>t</p>{/if}{#each [] as _}{#if on}<div>t</div>t{/if}{:else}<span class="c">t</span>{/each}</section>t<section>{#if off}<div>ttt</div>{#if off}t<div>t</div>{:else}t<p>t</p>{/if}{/if}</section><Child><i slot="x">t</i><p class="c">t</p></Child><i class="probe"></i>

<style>
	section {
		~ section {
			border-top-style: dotted;
		}
	}
	.a {
		> p {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
