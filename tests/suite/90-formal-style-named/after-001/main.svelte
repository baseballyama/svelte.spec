<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<p class="c">t</p><p>t</p><Child><b slot="x">t</b><span>t</span>{#if off}<p>t</p>{:else}<i>t</i>{/if}</Child><i class="probe"></i>

<style>
	.c + p {
		border-top-style: dotted;
	}
	p ~ b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
