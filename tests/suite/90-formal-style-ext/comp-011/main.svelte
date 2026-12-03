<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<b>t</b>{#key on}<p>t</p><div class="a">{#if off}t{:else}t{/if}<span>t</span><div class="b"><p>t</p></div></div>{/key}<Child>{#each [] as _}t<div class="a"><div>t</div><div class="a">t</div></div>{/each}{#key on}{#each [1,2] as _}t{/each}{/key}</Child>{#if off}{#each [] as _}{#each [1] as _}<div class="b">t</div>t{/each}{#key on}<div>t</div>{/key}{:else}<p class="a">t</p>{/each}{:else}tt{/if}<i class="probe"></i>

<style>
	b + p + .a {
		border-top-style: dotted;
	}
	b + p + div {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
