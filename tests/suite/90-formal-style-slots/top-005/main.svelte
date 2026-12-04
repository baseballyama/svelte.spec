<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [] as _}<section class="a">t</section><i class="c">t</i>{/each}<b slot="x">t</b></Child><p>t</p><i class="probe"></i>

<style>
	b + p {
		border-top-style: dotted;
	}
	b + p {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
