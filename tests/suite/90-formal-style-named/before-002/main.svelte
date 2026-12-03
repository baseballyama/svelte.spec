<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#each [1,2] as _}{#if off}{#each [1] as _}t<p>t</p>{:else}t{/each}<div>t</div>{:else}{#if off}<span class="c">t</span>{/if}<div><div>t</div>t</div>{/if}{/each}{#each [1,2] as _}{#each [1,2] as _}{#if off}<p>t</p>{:else}<p>t</p>t{/if}<i>t</i>{/each}{/each}<Child><span class="c">t</span><span>t</span><b slot="x">t</b></Child><section>t</section><i class="probe"></i>

<style>
	div ~ i ~ span {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
