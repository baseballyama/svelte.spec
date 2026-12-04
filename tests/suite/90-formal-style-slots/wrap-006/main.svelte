<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}<p>t</p>{:else}<div class="c">t</div>{/if}<Child><span>t</span><div class="a">{#each [1,2] as _}t{/each}</div>t<b slot="x">t</b></Child>t<i class="probe"></i>

<style>
	.c ~ b {
		border-top-style: dotted;
	}
	span + p + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
