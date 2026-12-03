<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i><section>t</section><Child><b slot="x">t</b>t{#if off}<div class="c">t</div>{#if on}<span class="a">t</span>t{:else}t{/if}{/if}</Child>t<i class="probe"></i>

<style>
	section ~ section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
