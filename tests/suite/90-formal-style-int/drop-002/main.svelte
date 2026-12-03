<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t<p>t</p><Child><div><p>t</p><section class="b">t</section><Child><section class="a">t</section><p>t</p><i>t</i><b slot="x">t</b></Child></div>{#if on}{#each [1,2] as _}t<section class="b">t</section>{/each}<i>t</i>{/if}<b slot="x">t</b></Child><i class="probe"></i>

<style>
	.b + i {
		border-top-style: dotted;
	}
	p ~ .b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
