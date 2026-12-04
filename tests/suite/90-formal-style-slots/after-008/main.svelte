<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div><i class="c">t</i><div><i>t</i>{#if on}<i class="a">t</i>t{/if}{#if off}<p>t</p>{/if}</div><p class="a">t</p></div><Child><i class="a">t</i><b slot="x">t</b></Child><div class="a"><section><div>t</div>{#each [1] as _}<div class="a">t</div>{:else}<p class="a">t</p>{/each}</section></div><i class="probe"></i>

<style>
	b + .a {
		border-top-style: dotted;
	}
	.a + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
