<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1] as _}<span class="c">t</span>{/each}<b slot="x">t</b></Child><section>t</section><i class="c">t</i><i class="a">t</i><i class="probe"></i>

<style>
	b + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
