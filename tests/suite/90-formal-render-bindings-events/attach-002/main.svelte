<script>
	let t = $state(0);
	// the attachments read `t`, so they run again when it changes (attach.tracking)
	const make = (name) => (node) => {
		t;
		console.log(name);
		return () => console.log('~' + name);
	};
	const fns = { f: make('f'), g: make('g'), h: make('h') };
	const table = ["h","","h","h","f"];
	let k = $state(1);
	let show = $state(true);
	const steps = [4,"rerun","rerun","rerun",1,2];
	let step = 0;
	const next = () => {
		const s = steps[step++];
		if (s === 'rerun') t++;
		else k = s;
	};
</script>

{#if show}<div {@attach table[k] ? fns[table[k]] : null}></div>{/if}
<button onclick={next}>next</button>
<button onclick={() => (show = false)}>hide</button>
