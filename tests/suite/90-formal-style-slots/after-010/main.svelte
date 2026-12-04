<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}{#if on}<span>t</span>{/if}t{/each}<p class="c">t</p>t<Child><b slot="x">t</b><section><i class="c">t</i><i class="a">t</i></section></Child><i class="probe"></i>

<style>
	span ~ b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
