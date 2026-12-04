<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span><Child><p slot="x">t</p>{#if off}{#if off}t<span>t</span>{/if}{:else}{#each [1,2] as _}<section class="a">t</section>t{:else}<p>t</p>{/each}{/if}</Child><Child><b slot="x">t</b>{#each [1] as _}{#if off}t{:else}t{/if}{/each}<div class="a">t<span class="c">t</span>{#each [1,2] as _}tt{/each}</div><div>t</div></Child><i>t</i><i class="probe"></i>

<style>
	.c :root {
		border-top-style: dotted;
	}
	b + :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
