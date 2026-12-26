<script>
	class Box {
		n = $state(0);
	}

	const box = new Box();
	const entry = $state({ n: 0 });
	const list = $state([1]);
	list.extra = 0;
	const map = new Map([['k', entry]]);

	$inspect(box).with((type) => console.log(`box ${type}`));
	$inspect(map).with((type) => console.log(`map ${type}`));
	$inspect(list).with((type) => console.log(`list ${type}`));
</script>

<button onclick={() => box.n++}>box</button>
<button onclick={() => entry.n++}>map</button>
<button onclick={() => (list.extra = 1)}>extra</button>
<button onclick={() => (list[0] = 2)}>element</button>
