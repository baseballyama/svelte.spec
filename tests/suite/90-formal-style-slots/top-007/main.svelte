<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i class="c">t</i><Child>t{#each [1,2] as _}<p>t</p>{/each}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	i + b {
		border-top-style: dotted;
	}
	.c + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
