<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p class="a" slot="x">t</p>{#if off}t{#if on}<p>t</p>{:else}<i class="a">t</i><section class="c">t</section>{/if}{/if}</Child><section class="a">{#each [] as _}{#if off}<div class="a">t</div>t{/if}{#if on}<p class="a">t</p><i class="a">t</i>{/if}{:else}{#if on}<i>t</i>{:else}<div>t</div>t{/if}{/each}</section>{#each [1,2] as _}<div>t</div><p>t</p>{/each}t<i class="probe"></i>

<style>
	:root ~ p {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
