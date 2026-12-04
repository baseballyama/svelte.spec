<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i><p class="a">t</p><Child>{#if off}{#if on}<section class="a">t</section>{:else}t{/if}{:else}<i class="c">t</i>{/if}{#if on}<p>t</p>{/if}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	.a + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
