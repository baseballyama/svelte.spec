<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>{#each [1] as _}t{/each}{#each [] as _}{#each [1,2] as _}<p class="a">t</p>t{/each}<section>t</section>{:else}t{/each}<div>t</div><b slot="x">t</b></Child><section><div class="a">t</div><div><section class="c">t</section><section class="a">t</section></div><Child><b slot="x">t</b>t</Child></section>{#if on}<p class="a">t</p>{:else}{#each [1,2] as _}<section>t</section>{:else}<p>t</p>{/each}<i>t</i>{/if}<i class="probe"></i>

<style>
	.c + section {
		border-top-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
