<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div class="c"><section class="a">t</section><p class="a">t</p><Child><b slot="x">t</b>{#if on}tt{/if}<section class="a"><p class="c">t</p><i class="a">t</i></section>{#if off}<section>t</section>{/if}</Child></div><span class="c">t</span><i class="probe"></i>

<style>
	section + b {
		border-top-style: dotted;
	}
	p ~ section {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
