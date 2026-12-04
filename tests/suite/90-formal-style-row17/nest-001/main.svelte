<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div>t</div><Child><span>t</span><b slot="x">t</b></Child><Child>t{#each [1,2] as _}<span class="a">t</span>{/each}<i class="c" slot="x">t</i></Child><i class="probe"></i>

<style>
	div {
		i {
			border-top-style: dotted;
		}
	}
	.c {
		div {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
