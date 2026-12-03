<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#each [1] as _}t{:else}<div class="b">t</div>{/each}{:else}<span>t</span>{/if}<Child><div>t</div><b slot="x">t</b></Child><i class="probe"></i>

<style>
	div + div ~ section {
		border-top-style: dotted;
	}
	div + div + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
