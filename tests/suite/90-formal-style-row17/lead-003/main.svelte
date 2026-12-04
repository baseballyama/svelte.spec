<script>
	let on = $state(true);
	let off = $state(false);
</script>

<p class="c">t</p>{#each [1,2] as _}{#if off}<p class="a">t</p>{/if}{/each}t<div>t</div><i class="probe"></i>

<style>
	div {
		> .c {
			border-top-style: dotted;
		}
	}
	p {
		~ i {
			border-right-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
