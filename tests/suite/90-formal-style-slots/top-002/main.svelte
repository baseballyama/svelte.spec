<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><div><div class="c">t</div></div><b slot="x">t</b>{#each [1,2] as _}<span>t</span>{/each}</Child><div class="a">t</div><i class="probe"></i>

<style>
	b ~ .a ~ b {
		border-top-style: dotted;
	}
	b ~ .a + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
