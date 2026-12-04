<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#each [] as _}{#if on}t{/if}{/each}{:else}<section><Child>t<b slot="x">t</b></Child></section>{/if}<section class="a"><span>t</span></section><i>t</i><i class="probe"></i>

<style>
	section + b {
		border-top-style: dotted;
	}
	span + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
