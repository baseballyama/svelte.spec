<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<span>t</span>t<Child>{#if on}<p class="c">t</p>{:else}{#each [1,2] as _}tt{/each}<div class="a">t</div>{/if}<i class="c">t</i><p class="a" slot="x">t</p>{#if on}{#each [1,2] as _}t<div>t</div>{:else}<p class="c">t</p>{/each}{#each [1,2] as _}<span class="c">t</span>{/each}{/if}</Child><i class="probe"></i>

<style>
	p {
		.c {
			border-top-style: dotted;
		}
	}
	.c {
		.c {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
