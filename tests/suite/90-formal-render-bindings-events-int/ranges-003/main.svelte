<script>
	// the buffered property of media elements is a getter installed here that returns a TimeRanges
	// object for the ranges [start, end] in globalThis.__ranges.prop; the test restores it
	const proto = window.HTMLMediaElement.prototype;
	const R = (globalThis.__ranges = { prop: [[0,5],[8,9]], sets: [], saved: Object.getOwnPropertyDescriptor(proto, "buffered") });
	Object.defineProperty(proto, "buffered", {
		configurable: true,
		get: () => {
			const r = R.prop;
			return { length: r.length, start: (i) => r[i][0], end: (i) => r[i][1] };
		}
	});
</script>

<video bind:buffered={null, (v) => R.sets.push(v)}></video>
