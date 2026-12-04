<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><p class="c">t</p><b slot="x">t</b><i class="c">t</i></Child><div>{#each [1,2] as _}<div class="a">tt</div>{/each}<section>t</section><span>t</span></div><div><i class="a">t</i></div><Child><div class="a">t</div><b slot="x">t</b></Child><i class="probe"></i>

<style>
	div ~ b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
