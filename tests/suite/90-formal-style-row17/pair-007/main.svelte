<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#each [] as _}{#each [1] as _}t{/each}{/each}{:else}<i class="c">t</i>{/if}t<Child>t<p class="c" slot="x">t</p>{#each [1] as _}<i>t</i>{/each}{#each [1,2] as _}<span>t</span>{#if on}<section class="a">t</section><section class="a">t</section>{:else}t{/if}{/each}</Child><i class="probe"></i>

<style>
	:root ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
