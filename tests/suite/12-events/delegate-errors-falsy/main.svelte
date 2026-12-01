<div onclick={() => console.log('outer')}>
	<button onclick={() => { console.log('inner'); throw 0; }}>zero</button>
</div>
<p><span onclick={() => { throw null; }}>null</span></p>
