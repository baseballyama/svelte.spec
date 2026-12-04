<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if off}{#if on}<span class="c">t</span>{:else}t{#if off}t<p>t</p>{:else}t{/if}{/if}{/if}<Child>t<b slot="x">t</b></Child><span>t</span><i class="probe"></i>

<style>
	b + span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
