<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<div>t</div><Child>{#each [1,2] as _}<p class="c">t</p>{:else}<section class="c">t</section>{/each}<p slot="x">t</p></Child><div class="a">t</div><i class="probe"></i>

<style>
	p {
		+ div {
			border-top-style: dotted;
		}
	}
	.a {
		> .c {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
