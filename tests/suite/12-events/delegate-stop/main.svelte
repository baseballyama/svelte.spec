<div onclick={() => console.log('outer')}>
	<button onclick={(e) => { console.log('button'); e.stopPropagation(); }}>a</button>
	<button onclick={(e) => { console.log('immediate'); e.stopImmediatePropagation(); }}>b</button>
</div>
