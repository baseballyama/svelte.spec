<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="c">t</p>{#each [1] as _}<section class="a">t<Child><p class="c">t</p><b slot="x">t</b><span>t</span></Child></section>{/each}<i class="probe"></i>

<style>
	.c ~ b + .a {
		border-top-style: dotted;
	}
	b ~ section + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
