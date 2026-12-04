<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1,2] as _}{#if on}<section class="a">t</section>{:else}t{/if}{/each}<b slot="x">t</b></Child><div><p class="a">t</p></div><i class="probe"></i>

<style>
	:root + b {
		border-top-style: dotted;
	}
	:root ~ div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
