<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<i>t</i><div><span>t</span><span class="a">t</span><Child><section class="a"><span>t</span>t</section>{#if on}t{:else}<div class="c">t</div>{/if}<i>t</i><b slot="x">t</b></Child></div><i class="probe"></i>

<style>
	:global(main) i + div {
		border-top-style: dotted;
	}
	:global(body) i ~ .a + span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
