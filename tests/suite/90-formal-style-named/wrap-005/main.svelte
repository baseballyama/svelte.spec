<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="a">t</p><Child><b slot="x">t</b><p class="a">t</p><div>t</div></Child>{#if on}<p class="a">t</p>{#each [1,2] as _}<p>t</p>{:else}<p>t</p>{/each}{/if}<i class="probe"></i>

<style>
	p + p + p {
		border-top-style: dotted;
	}
	p + b ~ p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
