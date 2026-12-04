<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div>{#if on}<section>t</section><section><p class="a">t</p></section>{/if}<Child>{#if off}tt{:else}<i class="a">t</i><span class="a">t</span>{/if}<b slot="x">t</b>tt</Child></div><span>t</span><i class="probe"></i>

<style>
	b ~ i + section {
		border-top-style: dotted;
	}
	span + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
