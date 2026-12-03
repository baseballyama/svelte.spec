<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><span class="b">t</span><Child>{#each [1,2] as _}<p>t</p>{:else}<div><i>t</i>t</div>{/each}<b slot="x">t</b></Child><p>t</p><i class="probe"></i>

<style>
	span + p {
		border-top-style: dotted;
	}
	p ~ span {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
