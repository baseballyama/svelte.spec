<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

{#if on}{#each [] as _}<i>t</i>{/each}t{/if}<Child>{#each [] as _}{#if on}<section>t</section>{:else}t<p>t</p>{/if}{/each}{#each [1,2] as _}<div class="c">t</div>{/each}<b slot="x">t</b>{#each [1] as _}{#each [] as _}<div>t</div>{:else}<section class="a">t</section>{/each}{/each}</Child><i class="probe"></i>

<style>
	b ~ span {
		border-top-style: dotted;
	}
	span ~ .a + b {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
