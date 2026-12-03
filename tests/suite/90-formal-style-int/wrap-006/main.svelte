<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#each [1,2] as _}<span class="b">t</span>{/each}<div>t</div>{:else}<section><Child><p class="a">t</p>t<div>t</div><b slot="x">t</b></Child></section><div class="a">t<p>t</p></div>{/if}t<div class="b"><span>t</span><div class="b"><i class="a">t</i><Child><section class="a">t</section><b slot="x">t</b></Child><span class="a">t</span></div><i>t</i></div><div>t</div><i class="probe"></i>

<style>
	.b + i {
		border-top-style: dotted;
	}
	.b + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
