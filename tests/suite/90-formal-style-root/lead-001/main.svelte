<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p>t</p>{#if off}<i class="c">t</i><section>t</section>{:else}{#if on}t{/if}{/if}<b slot="x">t</b><section><span>t</span></section></Child><i class="a">t</i><i class="probe"></i>

<style>
	:root ~ .a {
		border-top-style: dotted;
	}
	:root + .a {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
