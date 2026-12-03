<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span class="b">t</span><span>t</span><section><span class="a">t</span><Child>{#if off}t<i class="b">t</i>{:else}tt{/if}<b slot="x">t</b></Child><div class="a"><p>t</p><section class="a">t</section><p class="a">t</p></div></section><i class="probe"></i>

<style>
	section ~ .b + .a {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
