<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}<div class="c"><Child>t<b slot="x">t</b>t</Child><Child><b slot="x">t</b><div class="a">t</div><span class="c">t</span></Child></div>{:else}{#each [1,2] as _}<p class="a">t</p>{/each}{/if}<Child>{#each [1,2] as _}<i>t</i>{/each}t<b slot="x">t</b></Child><i>t</i><i class="a">t</i><i class="probe"></i>

<style>
	i + i + b {
		border-top-style: dotted;
	}
	.a + i ~ b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
