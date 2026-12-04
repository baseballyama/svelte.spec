<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div><i>t</i><section>{#if off}t{:else}<div>t</div>t{/if}<Child><i>t</i><b slot="x">t</b></Child></section><div>t</div></div><div><p class="c">t</p></div><i class="probe"></i>

<style>
	div {
		> div {
			border-top-style: dotted;
		}
	}
	b {
		> div {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
