<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div><i class="a">t</i><div><section>t</section></div><Child>{#each [1] as _}t{:else}t{/each}<section>tt</section><b slot="x">t</b></Child></div><Child><b slot="x">t</b><div class="a">t</div><span class="a">t</span><span>t</span></Child><i class="probe"></i>

<style>
	i ~ b {
		border-top-style: dotted;
	}
	div + section + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
