<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<section class="c"><i>t</i><i>t</i></section><span>t</span><div>{#each [1,2] as _}{#if on}<i class="c">t</i>{:else}<span>t</span>{/if}{/each}<Child>{#each [1,2] as _}<section>t</section>{:else}<span>t</span>{/each}<b slot="x">t</b><i>t</i></Child><p>t</p></div><i class="probe"></i>

<style>
	:root i {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
