<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i><Child><b slot="x">t</b><p>t</p>{#if off}{#each [1] as _}t{:else}t{/each}{:else}{#each [] as _}t{:else}t{/each}{/if}</Child><i class="probe"></i>

<style>
	i + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
