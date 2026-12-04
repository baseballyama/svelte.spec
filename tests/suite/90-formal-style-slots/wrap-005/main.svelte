<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#if off}{#if off}t<section class="c">t</section>{:else}t<p>t</p>{/if}<section class="c"><section class="a">t</section>t</section>{/if}t{:else}<section><Child><div class="c">t</div><p>t</p>t<b slot="x">t</b></Child><section>ttt</section><p class="a">t</p></section>t{/if}<section>t</section><i class="probe"></i>

<style>
	section + b ~ section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
