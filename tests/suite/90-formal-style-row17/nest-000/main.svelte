<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p>t</p><Child>{#if on}{#each [1,2] as _}t{/each}{#each [1,2] as _}<span>t</span><div>t</div>{/each}{/if}{#if on}<p class="c">t</p>{#if on}<div class="c">t</div>{:else}t{/if}{:else}<i class="a">t</i>{/if}<p class="a" slot="x">t</p>{#each [1] as _}{#each [1,2] as _}<div>t</div><div>t</div>{/each}{#each [1,2] as _}tt{:else}t{/each}{:else}t{/each}</Child><i>t</i><i class="probe"></i>

<style>
	div {
		span {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
