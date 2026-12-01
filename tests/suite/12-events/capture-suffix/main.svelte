<div onclickcapture={(e) => console.log('outer capture', e.eventPhase)} onclick={() => console.log('outer bubble')}>
	<button onclickcapture={(e) => console.log('target capture', e.eventPhase)} onclick={() => console.log('target bubble')}>x</button>
</div>
