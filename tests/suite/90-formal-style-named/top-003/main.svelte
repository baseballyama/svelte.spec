<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child><b slot="x">t</b><div>{#each [1,2] as _}<span>t</span>t{/each}<div>t</div></div><i class="c">t</i></Child><Child><b slot="x">t</b><section>t</section></Child><i class="probe"></i>

<style>
	b + b {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
