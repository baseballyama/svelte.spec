<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<i>t</i>{/if}<div><Child>{#each [1,2] as _}tt{/each}<b slot="x">t</b></Child><Child><b slot="x">t</b><p>t</p></Child><Child><span>t</span><b slot="x">t</b></Child></div><i class="probe"></i>

<style>
	i + div {
		border-top-style: dotted;
	}
	b + b + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
